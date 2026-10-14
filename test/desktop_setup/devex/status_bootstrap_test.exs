defmodule DesktopSetup.Devex.StatusBootstrapTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.StatusBootstrap

  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @capability "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

  test "accepts only a pinned loopback TLS status grant for the exact target" do
    bootstrap = bootstrap()

    assert {:ok, grant} = StatusBootstrap.validate(bootstrap, @target, @now)
    assert grant.target == @target
    assert grant.endpoint == bootstrap["endpoint"]
    assert grant.expires_at == DateTime.add(@now, 60, :second) |> DateTime.to_iso8601()
    assert StatusBootstrap.max_lifetime_seconds() == 60
    refute inspect(grant) =~ @capability
  end

  test "rejects operations other than status and target mismatches" do
    assert {:error, :invalid_bootstrap} =
             StatusBootstrap.validate(bootstrap(%{"operation" => "reload"}), @target, @now)

    other_target = Map.put(@target, "device", "00000000-0000-0000-0000-000000000000")

    assert {:error, :target_mismatch} =
             StatusBootstrap.validate(bootstrap(), other_target, @now)
  end

  test "rejects network endpoints, unpinned TLS, malformed capabilities, and extra fields" do
    invalid_bootstraps = [
      bootstrap(%{
        "endpoint" => %{
          "scheme" => "http",
          "host" => "127.0.0.1",
          "port" => 43121,
          "path" => "/v1/status"
        }
      }),
      bootstrap(%{
        "endpoint" => %{
          "scheme" => "https",
          "host" => "192.168.1.10",
          "port" => 43121,
          "path" => "/v1/status"
        }
      }),
      bootstrap(%{"server_certificate_sha256" => "not-a-pin"}),
      bootstrap(%{"capability" => "short"}),
      Map.put(bootstrap(), "unexpected", "value")
    ]

    for invalid <- invalid_bootstraps do
      assert {:error, _reason} = StatusBootstrap.validate(invalid, @target, @now)
    end
  end

  test "rejects future, expired, and overlong grants at microsecond precision" do
    assert {:error, :invalid_or_expired_grant} =
             StatusBootstrap.validate(
               bootstrap(%{
                 "issued_at" => DateTime.add(@now, 1, :second) |> DateTime.to_iso8601()
               }),
               @target,
               @now
             )

    assert {:error, :invalid_or_expired_grant} =
             StatusBootstrap.validate(
               bootstrap(%{
                 "expires_at" => DateTime.add(@now, -1, :microsecond) |> DateTime.to_iso8601()
               }),
               @target,
               @now
             )

    assert {:error, :invalid_or_expired_grant} =
             StatusBootstrap.validate(
               bootstrap(%{
                 "expires_at" =>
                   DateTime.add(@now, 60, :second)
                   |> DateTime.add(1, :microsecond)
                   |> DateTime.to_iso8601()
               }),
               @target,
               @now
             )
  end

  defp bootstrap(overrides \\ %{}) do
    Map.merge(
      %{
        "schema_version" => 1,
        "operation" => "status",
        "target" => @target,
        "endpoint" => %{
          "scheme" => "https",
          "host" => "127.0.0.1",
          "port" => 43_121,
          "path" => "/v1/status"
        },
        "server_certificate_sha256" => String.duplicate("a", 64),
        "capability" => @capability,
        "issued_at" => DateTime.to_iso8601(@now),
        "expires_at" => DateTime.add(@now, 60, :second) |> DateTime.to_iso8601()
      },
      overrides
    )
  end
end
