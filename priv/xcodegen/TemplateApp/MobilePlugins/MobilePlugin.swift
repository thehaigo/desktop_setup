import Foundation
import Security

protocol MobilePlugin {
    /// Called on the main queue. Complete with an object containing "status" and either "value" or "code".
    func invoke(_ action: String, input: [String: Any], completion: @escaping ([String: Any]) -> Void)
}

struct RegisteredMobilePlugin {
    let plugin: any MobilePlugin
    let actions: Set<String>
}

enum MobilePluginWire {
    static let maximumFrameBytes = 32 * 1024
    private static let maximumJSONBytes = 16 * 1024

    static func makeSessionToken() -> String? {
        var bytes = [UInt8](repeating: 0, count: 32)
        let result = bytes.withUnsafeMutableBytes {
            SecRandomCopyBytes(kSecRandomDefault, $0.count, $0.baseAddress!)
        }
        guard result == errSecSuccess else { return nil }
        return bytes.map { String(format: "%02x", $0) }.joined()
    }

    static func isAuthorized(_ suppliedToken: String, expectedToken: String?) -> Bool {
        guard let expectedToken, suppliedToken.utf8.count == expectedToken.utf8.count else {
            return false
        }
        return zip(suppliedToken.utf8, expectedToken.utf8).reduce(UInt8(0)) {
            $0 | ($1.0 ^ $1.1)
        } == 0
    }

    static func validIdentifier(_ id: String) -> Bool {
        guard (1...64).contains(id.utf8.count) else { return false }
        return id.utf8.allSatisfy {
            (65...90).contains($0) || (97...122).contains($0) || (48...57).contains($0)
                || $0 == 45 || $0 == 95
        }
    }

    static func decodeInput(_ encoded: String) -> [String: Any]? {
        guard encoded.utf8.count <= (maximumJSONBytes + 2) / 3 * 4,
              let data = Data(base64Encoded: encoded),
              data.count <= maximumJSONBytes,
              let value = try? JSONSerialization.jsonObject(with: data) else {
            return nil
        }
        return value as? [String: Any]
    }

    static func resultEvent(requestID: String, result: [String: Any]) -> Data? {
        let status = result["status"] as? String
        let valid = (status == "ok" && result["value"] != nil)
            || (status == "error" && (result["code"] as? String).map(validIdentifier) == true)
        let data: Data
        if valid, JSONSerialization.isValidJSONObject(result),
           let encoded = try? JSONSerialization.data(withJSONObject: result),
           encoded.count <= maximumJSONBytes {
            data = encoded
        } else {
            data = Data(#"{"status":"error","code":"invalid_response"}"#.utf8)
        }
        return try? JSONSerialization.data(withJSONObject: [
            "mobile_plugin.result", requestID, data.base64EncodedString(),
        ])
    }
}
