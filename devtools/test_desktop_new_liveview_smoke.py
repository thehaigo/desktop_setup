from __future__ import annotations

import os
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from devtools.desktop_new_liveview_smoke import (
    SmokeFailure,
    ToolchainMismatch,
    _assert_toolchain_matches,
    _command_environment,
    _expected_toolchain,
    _install_fixtures,
    _verify_test_output,
)


def write_android_main_activity(project: Path) -> Path:
    path = project / "native/android/app/src/main/java/com/example/generated/MainActivity.kt"
    path.parent.mkdir(parents=True)
    path.write_text(
        "package com.example.generated\n"
        "import android.view.View\n"
        "import android.webkit.WebView\n"
        "import androidx.activity.result.contract.ActivityResultContracts\n"
        "class MainActivity {\n"
        "    private lateinit var webView: WebView\n"
        "    override fun onCreate() {\n"
        "        webView = findViewById(R.id.browser)\n"
        "        if (::bridge.isInitialized) {\n"
        "            bridge.setWebView(webView)\n"
        "        }\n"
        "    }\n"
        "    override fun onStop() {\n"
        "    }\n"
        "}\n",
        encoding="utf-8",
    )
    return path


class GeneratedAppSmokeOutputTest(unittest.TestCase):
    def test_parses_current_exunit_trace_summary_and_requires_smoke_name(self) -> None:
        output = (
            " * test renders the generated page and completes a LiveView event round trip\n"
            "Result: 6 passed\n"
        )

        self.assertEqual(
            _verify_test_output(output),
            {"tests": 6, "failures": 0, "smoke_test_reported": True},
        )

    def test_accepts_classic_exunit_summary(self) -> None:
        output = "renders the generated page and completes a LiveView event round trip\n6 tests, 0 failures\n"
        self.assertEqual(_verify_test_output(output)["tests"], 6)

    def test_rejects_unrecognized_or_missing_smoke_summary(self) -> None:
        with self.assertRaises(SmokeFailure):
            _verify_test_output("some test output but no summary")

        with self.assertRaises(SmokeFailure):
            _verify_test_output("Result: 6 passed\n")

    def test_fixtures_route_root_and_install_a_webview_liveview_event_hook(self) -> None:
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            main_activity = write_android_main_activity(project)
            app_slug = "desktop_acceptance_a1b2c3d4"
            app_module = "DesktopAcceptanceA1b2c3d4"
            router = project / "lib" / f"{app_slug}_web" / "router.ex"
            router.parent.mkdir(parents=True)
            router.write_text('    get "/", PageController, :home\n', encoding="utf-8")
            page_test = (
                project / "test" / f"{app_slug}_web" / "controllers" / "page_controller_test.exs"
            )
            page_test.parent.mkdir(parents=True)
            page_test.write_text(
                'assert html_response(conn, 200) =~ "Peace of mind from prototype to production"\n',
                encoding="utf-8",
            )
            app_js = project / "assets" / "js" / "app.js"
            app_js.parent.mkdir(parents=True)
            app_js.write_text(
                'const liveSocket = new LiveSocket("/live", Socket, {\n'
                '  hooks: {...colocatedHooks},\n'
                '  params: {_csrf_token: csrfToken}\n',
                encoding="utf-8",
            )

            _install_fixtures(project, app_slug, app_module)

            router_text = router.read_text(encoding="utf-8")
            self.assertIn('live "/", HostSmokeLive', router_text)
            self.assertNotIn('get "/", PageController, :home', router_text)
            page_test_text = page_test.read_text(encoding="utf-8")
            self.assertIn('~s|id="count-value">0</span>|', page_test_text)
            smoke_live = (
                Path(__file__).resolve().parent
                / "fixtures"
                / "desktop_new_liveview_smoke"
                / "host_smoke_live.ex"
            ).read_text(encoding="utf-8")
            self.assertIn('id="count-value"', smoke_live)
            generated_live_module = (
                project / "lib" / f"{app_slug}_web" / "live" / "host_smoke_live.ex"
            ).read_text(encoding="utf-8")
            self.assertIn(f"defmodule {app_module}Web.HostSmokeLive", generated_live_module)
            self.assertIn('"smoke_webview_event"', app_js.read_text(encoding="utf-8"))
            generated_app_js = app_js.read_text(encoding="utf-8")
            self.assertIn(
                "hooks: {...DesktopSmokeHooks, ...colocatedHooks},",
                generated_app_js,
            )
            self.assertEqual(generated_app_js.count("  hooks:"), 1)
            self.assertIn("new MutationObserver(syncDesktopSmokeAccessibility)", generated_app_js)
            generated_main_activity = main_activity.read_text(encoding="utf-8")
            self.assertIn("updateSmokeAccessibility(status: String, count: String)", generated_main_activity)
            self.assertIn("webView.addJavascriptInterface(this, \"DesktopSmokeAccessibility\")", generated_main_activity)
            self.assertIn("setOnClickListener", generated_main_activity)

    def test_ios_only_fixture_installs_liveview_hook_without_android_scaffold(self) -> None:
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            app_slug = "desktop_ios_smoke"
            app_module = "DesktopIosSmoke"
            router = project / "lib" / f"{app_slug}_web" / "router.ex"
            router.parent.mkdir(parents=True)
            router.write_text('    get "/", PageController, :home\n', encoding="utf-8")
            page_test = project / "test" / f"{app_slug}_web" / "controllers" / "page_controller_test.exs"
            page_test.parent.mkdir(parents=True)
            page_test.write_text(
                'assert html_response(conn, 200) =~ "Peace of mind from prototype to production"\n',
                encoding="utf-8",
            )
            app_js = project / "assets" / "js" / "app.js"
            app_js.parent.mkdir(parents=True)
            app_js.write_text(
                'const liveSocket = new LiveSocket("/live", Socket, {\n'
                '  hooks: {...colocatedHooks},\n'
                '  params: {_csrf_token: csrfToken}\n',
                encoding="utf-8",
            )

            _install_fixtures(project, app_slug, app_module)

            self.assertIn('live "/", HostSmokeLive', router.read_text(encoding="utf-8"))
            self.assertIn(
                "hooks: {...DesktopSmokeHooks, ...colocatedHooks},",
                app_js.read_text(encoding="utf-8"),
            )
            self.assertFalse((project / "native/android").exists())

    def test_fixture_hook_injection_accepts_params_with_trailing_comma(self) -> None:
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            write_android_main_activity(project)
            app_slug = "desktop_acceptance_a1b2c3d4"
            app_module = "DesktopAcceptanceA1b2c3d4"
            router = project / "lib" / f"{app_slug}_web" / "router.ex"
            router.parent.mkdir(parents=True)
            router.write_text('    get "/", PageController, :home\n', encoding="utf-8")
            page_test = project / "test" / f"{app_slug}_web" / "controllers" / "page_controller_test.exs"
            page_test.parent.mkdir(parents=True)
            page_test.write_text(
                'assert html_response(conn, 200) =~ "Peace of mind from prototype to production"\n',
                encoding="utf-8",
            )
            app_js = project / "assets" / "js" / "app.js"
            app_js.parent.mkdir(parents=True)
            app_js.write_text(
                'const liveSocket = new LiveSocket("/live", Socket, {\n'
                '  hooks: {...colocatedHooks},\n'
                '  params: {_csrf_token: csrfToken},\n',
                encoding="utf-8",
            )

            _install_fixtures(project, app_slug, app_module)

            self.assertIn(
                "  hooks: {...DesktopSmokeHooks, ...colocatedHooks},\n"
                "  params: {_csrf_token: csrfToken},",
                app_js.read_text(encoding="utf-8"),
            )


class ToolchainPreflightTest(unittest.TestCase):
    mix_output = "Erlang/OTP 28 [erts-16.2]\n\nMix 1.19.5 (compiled with Erlang/OTP 28)\n"
    elixir_output = "Erlang/OTP 28 [erts-16.2]\n\nElixir 1.19.5 (compiled with Erlang/OTP 28)\n"
    erlang_path = Path("/mise/installs/erlang/28.3.1/bin/erl")

    def test_accepts_exact_expected_elixir_mix_and_otp_versions(self) -> None:
        self.assertEqual(
            _assert_toolchain_matches(
                self.mix_output,
                self.elixir_output,
                self.erlang_path,
                "1.19.5",
                "28.3.1",
            ),
            {"mix": "1.19.5", "elixir": "1.19.5", "otp": "28.3.1"},
        )

    def test_fails_closed_on_elixir_or_otp_mismatch(self) -> None:
        with self.assertRaisesRegex(ToolchainMismatch, "Expected Elixir/Mix 1.19.5"):
            _assert_toolchain_matches(
                self.mix_output.replace("1.19.5", "1.20.4"),
                self.elixir_output.replace("1.19.5", "1.20.4"),
                self.erlang_path,
                "1.19.5",
                "28.3.1",
            )

        with self.assertRaisesRegex(ToolchainMismatch, "Expected Erlang/OTP 27.3.4"):
            _assert_toolchain_matches(
                self.mix_output,
                self.elixir_output,
                self.erlang_path,
                "1.19.5",
                "27.3.4",
            )

    def test_defaults_are_the_script_pins(self) -> None:
        self.assertEqual(
            _expected_toolchain(),
            ("1.19.5", "28.3.1", "script defaults"),
        )

    def test_clears_version_mismatched_mise_mix_archives(self) -> None:
        with patch.dict(
            os.environ,
            {
                "MIX_HOME": "/mise/installs/elixir/1.20.4-otp-28/.mix",
                "MIX_ARCHIVES": "/mise/installs/elixir/1.20.4-otp-28/.mix/archives",
                "MIX_ENV": "prod",
            },
        ):
            environment = _command_environment("1.19.5")

        self.assertNotIn("MIX_HOME", environment)
        self.assertNotIn("MIX_ARCHIVES", environment)
        self.assertNotIn("MIX_ENV", environment)


if __name__ == "__main__":
    unittest.main()
