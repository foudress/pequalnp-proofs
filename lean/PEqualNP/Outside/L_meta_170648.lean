import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170648_aux

theorem PEqualNP.Outside.L_meta_170648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032170105766016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170648_aux.witness, PEqualNP.Outside.L_meta_170648_aux.basis, by decide, ?_⟩
  decide +kernel
