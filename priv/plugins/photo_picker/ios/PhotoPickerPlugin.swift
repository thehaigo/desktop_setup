import Foundation
import PhotosUI
import UIKit
import UniformTypeIdentifiers

final class PhotoPickerPlugin: NSObject, MobilePlugin, PHPickerViewControllerDelegate, UIAdaptivePresentationControllerDelegate {
    private static let maximumBytes: UInt64 = 25 * 1024 * 1024
    private var pending: (([String: Any]) -> Void)?
    private weak var activePicker: PHPickerViewController?

    func invoke(_ action: String, input: [String: Any], completion: @escaping ([String: Any]) -> Void) {
        guard action == "pick" else {
            completion(Self.error("unsupported"))
            return
        }
        guard input.isEmpty else {
            completion(Self.error("invalid_request"))
            return
        }
        guard pending == nil else {
            completion(Self.error("busy"))
            return
        }
        guard let presenter = Self.activePresenter() else {
            completion(Self.error("unavailable"))
            return
        }

        var configuration = PHPickerConfiguration()
        configuration.filter = .images
        configuration.selectionLimit = 1
        configuration.preferredAssetRepresentationMode = .current
        let picker = PHPickerViewController(configuration: configuration)
        picker.delegate = self
        pending = completion
        activePicker = picker
        presenter.present(picker, animated: true)
        picker.presentationController?.delegate = self
    }

    func picker(_ picker: PHPickerViewController, didFinishPicking results: [PHPickerResult]) {
        guard activePicker === picker else { return }
        activePicker = nil
        picker.dismiss(animated: true)
        guard let provider = results.first?.itemProvider else {
            finish(Self.error("cancelled"))
            return
        }
        guard let type = provider.registeredTypeIdentifiers.compactMap({ UTType($0) }).first(where: {
            $0.conforms(to: .image) && $0.preferredFilenameExtension != nil && $0.preferredMIMEType != nil
        }), let extensionName = type.preferredFilenameExtension, let mimeType = type.preferredMIMEType else {
            finish(Self.error("unavailable"))
            return
        }

        provider.loadFileRepresentation(forTypeIdentifier: type.identifier) { [weak self] url, _ in
            // The provider may delete its temporary file as soon as this callback returns.
            let result = Self.copyPickedImage(url, extensionName: extensionName, mimeType: mimeType)
            DispatchQueue.main.async { self?.finish(result) }
        }
    }

    func presentationControllerDidDismiss(_ presentationController: UIPresentationController) {
        guard presentationController.presentedViewController === activePicker else { return }
        activePicker = nil
        finish(Self.error("cancelled"))
    }

    private func finish(_ result: [String: Any]) {
        let completion = pending
        pending = nil
        completion?(result)
    }

    private static func activePresenter() -> UIViewController? {
        let root = UIApplication.shared.connectedScenes
            .compactMap { $0 as? UIWindowScene }
            .filter { $0.activationState == .foregroundActive }
            .flatMap { $0.windows }
            .first { $0.isKeyWindow }?.rootViewController
        var current = root
        while let controller = current {
            if let presented = controller.presentedViewController {
                guard !presented.isBeingPresented, !presented.isBeingDismissed else { return nil }
                current = presented
            } else if let navigation = controller as? UINavigationController,
                      let visible = navigation.visibleViewController {
                current = visible
            } else if let tabs = controller as? UITabBarController,
                      let selected = tabs.selectedViewController {
                current = selected
            } else {
                guard controller.viewIfLoaded?.window != nil, !controller.isBeingDismissed else {
                    return nil
                }
                return controller
            }
        }
        return nil
    }

    private static func copyPickedImage(_ source: URL?, extensionName: String, mimeType: String) -> [String: Any] {
        guard let source, source.isFileURL else { return error("unavailable") }
        let securityScope = source.startAccessingSecurityScopedResource()
        defer {
            if securityScope { source.stopAccessingSecurityScopedResource() }
        }
        var destination: URL?
        var copied = false
        let manager = FileManager.default
        defer {
            if !copied, let destination { try? manager.removeItem(at: destination) }
        }

        do {
            let values = try source.resourceValues(forKeys: [.isRegularFileKey, .isSymbolicLinkKey, .fileSizeKey])
            guard values.isRegularFile == true, values.isSymbolicLink == false,
                  let size = values.fileSize, size > 0 else { return error("unavailable") }
            guard UInt64(size) <= maximumBytes else { return error("file_too_large") }

            let directory = try manager.url(
                for: .cachesDirectory, in: .userDomainMask, appropriateFor: nil, create: true
            ).appendingPathComponent("MobilePluginPhotos", isDirectory: true)
            try manager.createDirectory(at: directory, withIntermediateDirectories: true)
            let target = directory.appendingPathComponent(UUID().uuidString).appendingPathExtension(extensionName)
            guard manager.createFile(atPath: target.path, contents: nil) else { return error("unavailable") }
            destination = target

            let input = try FileHandle(forReadingFrom: source)
            defer { try? input.close() }
            let output = try FileHandle(forWritingTo: target)
            defer { try? output.close() }
            var total: UInt64 = 0
            while let bytes = try input.read(upToCount: 64 * 1024), !bytes.isEmpty {
                total += UInt64(bytes.count)
                guard total <= maximumBytes else { return error("file_too_large") }
                try output.write(contentsOf: bytes)
            }
            guard total == UInt64(size) else { return error("unavailable") }
            copied = true
            return ["status": "ok", "value": ["path": target.path, "mime_type": mimeType]]
        } catch {
            return Self.error("unavailable")
        }
    }

    private static func error(_ code: String) -> [String: Any] {
        ["status": "error", "code": code]
    }
}
