# Build rules for one paper. Included from <slug>/paper/Makefile:
#
#   include ../../tex/common.mk
#
# Sources: main.tex, sections/*.tex, figures/*.tex, references.bib (all optional except main.tex).
# Output:  ../<Title-with-hyphens>.pdf (next to the result's README.md), named after \title{...} in main.tex;
#          intermediates in build/.

TEX_DIR  := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
TECTONIC ?= tectonic
OUT      ?= ../$(shell python3 $(TEX_DIR)/paper.py pdfname main.tex).pdf
SOURCES  := main.tex $(wildcard sections/*.tex) $(wildcard figures/*.tex) $(wildcard *.bib) $(TEX_DIR)/pubpaper.sty

.PHONY: all pdf clean watch arxiv

all: pdf
pdf: $(OUT)

$(OUT): $(SOURCES)
	@mkdir -p build
	$(TECTONIC) -X compile --keep-logs --outdir build -Z search-path=$(TEX_DIR) -Z deterministic-mode main.tex
	cp build/main.pdf $(OUT)

# Rebuild on every change (needs `brew install watchexec`).
watch:
	watchexec -w . -w $(TEX_DIR) -e tex,bib,sty -- $(MAKE) pdf

# arXiv source bundle ../arxiv.tar.gz: main.tex, sections/, figures/, pubpaper.sty and the BibTeX output main.bbl
# (arXiv does not run BibTeX), with full-line comments removed. arXiv compiles it with pdflatex.
arxiv: $(SOURCES)
	@mkdir -p build
	$(TECTONIC) -X compile --keep-logs --keep-intermediates --outdir build -Z search-path=$(TEX_DIR) -Z deterministic-mode main.tex
	rm -rf build/arxiv && mkdir -p build/arxiv/sections build/arxiv/figures
	for f in main.tex $(wildcard sections/*.tex) $(wildcard figures/*.tex); do sed '/^[[:space:]]*%/d' $$f > build/arxiv/$$f; done
	sed '/^[[:space:]]*%/d' $(TEX_DIR)/pubpaper.sty > build/arxiv/pubpaper.sty
	cp build/main.bbl build/arxiv/
	tar -czf ../arxiv.tar.gz -C build/arxiv .
	@echo "arXiv bundle: ../arxiv.tar.gz"; tar -tzf ../arxiv.tar.gz

clean:
	rm -rf build
