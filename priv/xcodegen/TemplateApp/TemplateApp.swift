//
//  TemplateApp.swift
//  TemplateApp
//

import SwiftUI

@main
struct TemplateApp: App {
    @Environment(\.scenePhase) var scenePhase
    
    var content = ContentView()

    init() {
        DesktopStartupTimeline.mark(.nativeAppEntry)
    }

    var body: some Scene {
        WindowGroup {
            self.content
        }
        .onChange(of: scenePhase) { _, phase in
            switch phase {
            case .inactive:
                print(".inactive")
            case .background:
                print(".background")
                if let bridge = Bridge.instance {
                    bridge.suspendForBackground()
                }
            case .active:
                print(".active")
                if let bridge = Bridge.instance {
                    bridge.reinit()
                }
            default: break
            }
        }

    }
}
