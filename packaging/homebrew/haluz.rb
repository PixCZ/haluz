# Source of the Homebrew formula in PixCZ/homebrew-tap. `.github/workflows/release.yml` drops this
# comment, fills in `url` and `sha256` for the released tag, adds the `bottle do` block for the
# Apple Silicon bottle, and pushes the result to the tap.
class Haluz < Formula
  desc "Stateless, sandboxed ripgrep + Tree-sitter type-aware MCP server"
  homepage "https://github.com/PixCZ/haluz"
  url "https://github.com/PixCZ/haluz/archive/refs/tags/v0.1.1.tar.gz"
  sha256 "REPLACE_WITH_RELEASE_TARBALL_SHA256"
  license "GPL-3.0-or-later"
  head "https://github.com/PixCZ/haluz.git", branch: "main"

  depends_on "rust" => :build

  def install
    system "cargo", "build", "--release", "--locked"
    bin.install "target/release/haluz", "target/release/haluz-setup"
  end

  def caveats
    <<~EOS
      To register haluz in your detected AI clients (GitHub Copilot, OpenCode, Claude, Antigravity, Cursor, Codex, etc.):
        haluz-setup setup

      To verify the OS kernel read-only / no-network / no-exec sandbox:
        haluz sandbox-check
    EOS
  end

  test do
    assert_match "haluz #{version}", shell_output("#{bin}/haluz --version")
    assert_match "haluz-setup #{version}", shell_output("#{bin}/haluz-setup --version")
    assert_match "sandbox-check", shell_output("#{bin}/haluz --help 2>&1")
  end
end
