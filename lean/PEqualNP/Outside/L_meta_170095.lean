import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170095_aux

theorem PEqualNP.Outside.L_meta_170095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170095_aux.witness, PEqualNP.Outside.L_meta_170095_aux.basis, by decide, ?_⟩
  decide +kernel
