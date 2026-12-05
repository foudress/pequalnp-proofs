import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171304_aux

theorem PEqualNP.Outside.L_meta_171304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431099392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171304_aux.witness, PEqualNP.Outside.L_meta_171304_aux.basis, by decide, ?_⟩
  decide +kernel
