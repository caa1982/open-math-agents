import OMAStatements.S_mo_181034
import Mathlib

open OMA.S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hM g
  have hg := hfin g
  have hfinite : ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := by
    have : Finite (Subgroup.zpowers g) := hg.finite_zpowers
    exact Set.toFinite _
  have h1 := hM _ hfinite
  rw [Nat.card_zpowers] at h1
  have hpos : 0 < orderOf g := hg.orderOf_pos
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_factorial hpos h1
