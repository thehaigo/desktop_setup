defmodule MobileSetup.AndroidScaffoldTest do
  use ExUnit.Case, async: false

  test "JNI mangling escapes separators and underscores for arbitrary generated packages" do
    assert Mix.Tasks.Mobile.Setup.Android.jni_mangle_binary_name("com.example.widget_v2.Bridge") ==
             "com_example_widget_1v2_Bridge"

    assert Mix.Tasks.Mobile.Setup.Android.jni_mangle_binary_name(
             "net.company.deep_namespace.widget_v2.Bridge"
           ) == "net_company_deep_1namespace_widget_1v2_Bridge"

    assert Mix.Tasks.Mobile.Setup.Android.jni_mangle_binary_name("org.example.foo$Bar") ==
             "org_example_foo_00024Bar"
  end

  test "rewrites the safe ZIP extractor package in generated Android projects" do
    root = MobileSetup.Test.TempDir.create!("android-scaffold")
    on_exit(fn -> File.rm_rf!(root) end)

    File.write!(
      Path.join(root, "mix.exs"),
      """
      defmodule SamplePhoenix.MixProject do
        use Mix.Project

        def project, do: [app: :sample_app]
      end
      """
    )

    assert :ok =
             File.cd!(root, fn ->
               Mix.Tasks.Mobile.Setup.Android.run(["--scaffold-only"])
             end)

    android_root = Path.join(root, "native/android")
    package_path = "app/src/main/java/com/example/sampleapp"
    bridge = File.read!(Path.join(android_root, "#{package_path}/Bridge.kt"))
    extractor = File.read!(Path.join(android_root, "#{package_path}/SafeZipExtractor.kt"))
    native_lib = File.read!(Path.join(android_root, "app/src/main/cpp/native-lib.cpp"))

    refute File.exists?(Path.join(android_root, "erlang-libs"))
    refute File.exists?(Path.join(android_root, "app/src/main/assets/app.zip"))
    refute File.exists?(Path.join(root, "_build/mobile_setup/setup-assets"))
    assert bridge =~ "package com.example.sampleapp"
    assert native_lib =~ "Java_com_example_sampleapp_Bridge_startErlang"
    refute native_lib =~ "Java_TEMPLATE_PACKAGE_Bridge_startErlang"
    assert bridge =~ "RUSTLER_BEAM_LIBRARY_PATH"
    assert bridge =~ "SafeZipExtractor.extract"
    assert extractor =~ "package com.example.sampleapp"
    refute extractor =~ "package com.example.template_app"
  end
end
