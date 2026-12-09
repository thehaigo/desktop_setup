defmodule DesktopSetup.Devex.DeployProfile do
  @moduledoc false

  @common ~w(app_id api_base_url)
  @ios ~w(xcode_project scheme export_options)
  @android ~w(gradle_task aab_path)

  def read(cwd, name, os) do
    with {:ok, %{type: :regular, size: size}} when size <= 65_536 <-
           File.lstat(Path.join(cwd, "deploy.yml")),
         {:ok, text} <- File.read(Path.join(cwd, "deploy.yml")),
         true <- String.valid?(text),
         {:ok, profiles} <- parse(text),
         {:ok, profile} <- Map.fetch(profiles, name),
         :ok <- validate(profile, os),
         :ok <- validate_distinct_app_id(profiles, name, profile) do
      {:ok, profile}
    else
      :error -> {:error, "Selected profile is missing from deploy.yml."}
      {:error, message} when is_binary(message) -> {:error, message}
      _ -> {:error, "deploy.yml must be a regular UTF-8 file of at most 64 KiB."}
    end
  end

  # Deliberately a mapping-only YAML subset. No interpolation, YAML objects,
  # implicit typing, escape processing, aliases, or executable config.
  defp parse(text) do
    text
    |> String.split(~r/\r?\n/)
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, nil, %{}}, &line/2)
    |> case do
      {:ok, _section, profiles} -> {:ok, profiles}
      error -> error
    end
  end

  defp line({line, n}, {:ok, section, profiles} = acc) do
    entry = Regex.run(~r/^  ([a-z_]+): +([!-~][ -~]*)$/, line)

    cond do
      String.trim(line) == "" or String.starts_with?(String.trim_leading(line), "#") ->
        {:cont, acc}

      match = Regex.run(~r/^([a-z][a-z0-9_]*-(?:ios|android)-(?:stg|prd)):\s*$/, line) ->
        [_, name] = match

        if Map.has_key?(profiles, name),
          do: invalid_line(n),
          else: {:cont, {:ok, name, Map.put(profiles, name, %{})}}

      section && entry ->
        [_, key, raw] = entry
        value = String.trim_trailing(raw)

        with true <- key in (@common ++ @ios ++ @android),
             false <- Map.has_key?(profiles[section], key),
             {:ok, value} <- scalar(value) do
          {:cont, {:ok, section, put_in(profiles, [section, key], value)}}
        else
          _ -> invalid_line(n)
        end

      true ->
        invalid_line(n)
    end
  end

  defp scalar(value) do
    case Regex.run(~r/^(?:"([^"\\]+)"|'([^'\\]+)'|([A-Za-z0-9_.\/:@ -]+))$/, value,
           capture: :all_but_first
         ) do
      nil -> :error
      captures -> {:ok, Enum.find(captures, &(&1 != ""))}
    end
  end

  defp invalid_line(n),
    do: {:halt, {:error, "Unsupported or duplicate deploy.yml entry on line #{n}."}}

  defp validate(profile, os) do
    allowed = @common ++ if(os == "ios", do: @ios, else: @android)

    with true <- Enum.all?(Map.keys(profile), &(&1 in allowed)),
         %{"app_id" => id, "api_base_url" => url} <- profile,
         true <- Regex.match?(~r/^[A-Za-z][A-Za-z0-9_-]*(?:\.[A-Za-z0-9_-]+)+$/, id),
         true <- os != "android" or Regex.match?(~r/^[A-Za-z]\w*(?:\.[A-Za-z]\w*)+$/, id),
         true <- valid_url?(url) do
      :ok
    else
      _ -> {:error, "Selected profile requires a valid app_id and public https api_base_url."}
    end
  end

  defp validate_distinct_app_id(profiles, name, %{"app_id" => id}) do
    other =
      if String.ends_with?(name, "-stg"),
        do: String.replace_suffix(name, "-stg", "-prd"),
        else: String.replace_suffix(name, "-prd", "-stg")

    if get_in(profiles, [other, "app_id"]) == id,
      do: {:error, "Staging and production profiles must use different app IDs."},
      else: :ok
  end

  defp valid_url?(value) do
    case URI.new(value) do
      {:ok, %URI{scheme: "https", host: host, userinfo: nil, query: nil, fragment: nil}}
      when is_binary(host) and host != "" ->
        Regex.match?(~r/^[A-Za-z0-9.-]+$/, host)

      _ ->
        false
    end
  end
end
