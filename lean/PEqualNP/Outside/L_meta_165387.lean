import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165387_aux

theorem PEqualNP.Outside.L_meta_165387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966902364634888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165387_aux.witness, PEqualNP.Outside.L_meta_165387_aux.basis, by decide, ?_⟩
  decide +kernel
