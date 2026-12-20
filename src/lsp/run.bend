# lsp/run: the container; `bolt lsp` runs it. Native only: the JS lane
# overflows its stack on big messages.
import Base
import ./docs.bend as Docs
import ./checker/host.bend as Host
import ./server.bend as Server
import ./transport/stdio.bend as Stdio
import ./files/disk.bend as Disk
import ./checker/answer.bend as C
import ./checker/overlay.bend as Overlay

# Instantiate the host once, outside the server's transport templates.
def live(path: String, text: String, docs: List<&2, Docs.Doc>) -> IO(C.Answer):  # noqa: L001 host
  Overlay.check(~Host.new(), path, text, docs)

# the server over stdio, reading the disk
def run() -> IO(Unit):  # noqa: L001 host
  do IO<Unit>:
    h : Stdio.Stdio <- Stdio.open()
    Server.serve(~Stdio.Stdio, ~Stdio.new(), ~Disk.new(),
      ~C.Live{live}, 4294967295n, h, [])
