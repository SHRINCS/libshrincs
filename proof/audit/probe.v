(* SPDX-License-Identifier: MIT
 *
 * libshrincs - formally verified SHRINCS implementations.
 * Copyright (c) 2026 remix7531 <remix7531@mailbox.org>
 *)

From Shrincs Require Import theorem.

Set Printing Width 4000.

Print Assumptions shrincs_correct_and_secure.
Print Assumptions shrincs_fxmss_correct_and_secure.
Print Assumptions shrincs_full_correct_and_secure.
Print Assumptions shrincs_suf_secure.
Print Assumptions sha256_c_correct.

Print Assumptions shrincs_smtcr_rom_bound.
Print Assumptions shrincs_smpre_rom_bound.
Print Assumptions shrincs_smud_rom_bound.
Print Assumptions shrincs_prfs_rom_bound.
Print Assumptions shrincs_tcrx_rom_bound.
Print Assumptions shrincs_fors_dspr_rom_bound.

Print Assumptions shrincs_itsr_rom_bound.
Print Assumptions shrincs_itsr_rom_numeric_bound.

Print Assumptions wots_c_grind_rom_bound.
Print Assumptions fxmss_grind_rom_bound.
Print Assumptions fxmss_grind_strong_rom_bound.
