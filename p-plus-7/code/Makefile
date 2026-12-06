# Plain build without cmake:   make          (or: make NATIVE=1 for -march=native, make CXX=clang++)
# Result: ./pplus7
CXX ?= g++
CXXFLAGS ?= -O3
CXXFLAGS += -std=c++17
ifeq ($(NATIVE),1)
CXXFLAGS += -march=native
endif
LDLIBS += -pthread

SRC := $(wildcard src/*.cpp)
OBJ := $(SRC:src/%.cpp=build/%.o)
DEP := $(OBJ:.o=.d)

pplus7: $(OBJ)
	$(CXX) $(CXXFLAGS) -o $@ $(OBJ) $(LDLIBS)

build/%.o: src/%.cpp | build
	$(CXX) $(CXXFLAGS) -pthread -MMD -MP -c $< -o $@

build:
	mkdir -p build

clean:
	rm -rf build pplus7 rowcheck

-include $(DEP)

# independent check of the row data against Part I, Lemma 2.8 (control (d) of Section A.4.4)
rowcheck: check/rowcheck.cpp src/template.cpp src/template.h
	$(CXX) $(CXXFLAGS) -Isrc -o $@ check/rowcheck.cpp src/template.cpp

.PHONY: clean
