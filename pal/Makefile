# Verify mimalloc with PAL.
#
#   source ../../toolchain/env.sh      # PAL_DIR, F*, clang
#   make -C pal -j64                    # translate, then verify every generated module
#   make -C pal translate               # translation only
#
# Only the function bodies listed in `FUNCS` are translated and verified; every
# other function is an external declaration whose contract is assumed (the
# default PAL contract unless annotated). See `README.md` for the trusted base.

PAL_DIR   ?= $(abspath ../../pal)
PAL       ?= $(PAL_DIR)/target/release/pal
FSTAR_EXE ?= fstar.exe --include $(PAL_DIR)/pulse --include $(PAL_DIR)/pulse/_cache
BUILD     ?= build
OUT_DIR   ?= $(BUILD)/out
CACHE_DIR ?= $(BUILD)/_cache
JOBS      ?= 64

ROOT      := ..
SOURCES   := $(ROOT)/src/alloc/page.c $(ROOT)/src/alloc/alloc.c
PAL_OPTS  := -I $(ROOT)/include --include pal-config.h

# Leaf helpers: address arithmetic and the free-list link codec
FUNCS := mi_addr mi_ptr_pack mi_memtag_load mi_page_start mi_page_codec \
         mi_block_decode mi_block_encode mi_block_link mi_block_next \
         mi_block_set_next_ex mi_block_set_next mi_page_block_at mi_block_after \
         mi_page_free_list_extend \
         mi_page_block_size mi_page_usable_block_size mi_bounds_user_size mi_ptr_bounded_data \
         mi_page_malloc_zero \
         mi_xused_used_count mi_check_padding_on_free mi_check_double_free mi_page_usable_size_of \
         mi_block_free_clear _mi_page_qsbr_clear mi_free_block_local \
         mi_page_used mi_page_all_free mi_block_next_is_valid mi_page_capacity_size mi_page_thread_collect_to_local \
         mi_page_local_free_to_free_now _mi_page_free_collect
FUNCS += $(EXTRA_FUNCS)

HEADERS := $(shell find $(ROOT)/include -name '*.h') pal-config.h
# Files #included by the SOURCES outside include/
INCLUDED_C := $(ROOT)/src/alloc/free.c $(ROOT)/src/alloc/page.h

.PHONY: all translate verify clean
all: verify

translate: $(OUT_DIR)/.stamp

$(OUT_DIR)/.stamp: $(SOURCES) $(INCLUDED_C) $(HEADERS) $(PAL) Makefile
	rm -rf $(OUT_DIR) && mkdir -p $(OUT_DIR)
	$(PAL) $(PAL_OPTS) $(addprefix --only-function ,$(FUNCS)) --outdir $(OUT_DIR) $(SOURCES) > $(BUILD)/translate.log 2>&1 || true
	@if grep -q '^error' $(BUILD)/translate.log; then grep -A8 '^error' $(BUILD)/translate.log; exit 1; fi
	rm -f $(BUILD)/.depend
	@touch $@

verify: translate
	@$(MAKE) --no-print-directory -j$(JOBS) -f $(PAL_DIR)/test/verify.mk \
		OUT_DIR=$(OUT_DIR) FSTAR_EXE="$(FSTAR_EXE)" CACHE_DIR=$(CACHE_DIR) \
		HELPERS=proofs DEPEND=$(BUILD)/.depend

clean:
	rm -rf $(BUILD)
