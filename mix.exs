defmodule MobileSetup.MixProject do
  use Mix.Project

  @version "0.2.2"
  @source_url "https://github.com/thehaigo/mobile_setup"

  def project do
    [
      app: :mobile_setup,
      version: @version,
      description: "elixir-mobile native tooling for Phoenix on iOS and Android",
      elixir: "~> 1.16",
      package: package(),
      elixirc_paths: elixirc_paths(Mix.env()),
      test_ignore_filters: [&String.starts_with?(&1, "test/support/")],
      compilers: Mix.compilers(),
      start_permanent: Mix.env() == :prod,
      deps: deps()
    ]
  end

  defp elixirc_paths(env) when env in [:dev, :test], do: ["lib", "dev"]
  defp elixirc_paths(_), do: ["lib"]

  # Run "mix help compile.app" to learn about applications.
  def application do
    [
      extra_applications:
        [:logger] ++ if(Mix.env() in [:dev, :test], do: [:public_key, :ssl], else: [])
    ]
  end

  # Run "mix help deps" to learn about dependencies.
  defp deps do
    [
      {:owl, "~> 0.8", runtime: false}
    ]
  end

  defp package do
    %{
      maintainers: ["thehaigo"],
      files: [
        "lib",
        "priv",
        ".formatter.exs",
        "mix.exs",
        "README.md",
        "docs/setup-assets.md",
        "docs/ios-split-runtime.md",
        "docs/mobile-plugins.md"
      ],
      exclude_patterns: [
        ~r{^priv/xcodegen/(?:liberlang[^/]*\.xcframework|Carthage)(?:/|$)},
        ~r{^priv/android_sample/(?:erlang-libs|\.gradle|build|app/build|app/\.cxx|app/src/main/jniLibs)(?:/|$)},
        ~r{^priv/android_sample/app/src/main/assets/.*\.zip$}
      ],
      licenses: ["MIT"],
      links: %{
        "GitHub" => @source_url
      },
      source_url: @source_url
    }
  end
end
