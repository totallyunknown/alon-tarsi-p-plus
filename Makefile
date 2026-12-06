# The papers of this repository: <dir>/paper/ (LaTeX sources) -> <dir>/<Title-with-hyphens>.pdf.
#
#   make             build all papers
#   make p-plus-m    build one paper
#   make clean       remove the build/ directories
#
# The build rules and the style file are in tex/ (a copy of ../tex at the time of the split, so that the repository is
# self-contained).

PAPERS := p-plus-3-and-5 p-plus-m p-plus-7

.PHONY: all clean $(PAPERS)

all: $(PAPERS)

$(PAPERS):
	$(MAKE) -C $@/paper

clean:
	for p in $(PAPERS); do $(MAKE) -C $$p/paper clean; done
