defmodule DesktopSetup.Test.TempDir do
  @moduledoc false

  def create!(prefix) when is_binary(prefix) do
    create!(prefix, 0)
  end

  defp create!(_prefix, attempts) when attempts >= 100 do
    raise "could not create a unique temporary directory"
  end

  defp create!(prefix, attempts) do
    suffix = :crypto.strong_rand_bytes(8) |> Base.encode16(case: :lower)
    path = Path.join(System.tmp_dir!(), "#{prefix}-#{suffix}")

    case File.mkdir(path) do
      :ok ->
        path

      {:error, :eexist} ->
        create!(prefix, attempts + 1)

      {:error, reason} ->
        raise File.Error, reason: reason, action: "create temporary directory", path: path
    end
  end
end
