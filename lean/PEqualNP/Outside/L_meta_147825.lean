import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147825_aux

theorem PEqualNP.Outside.L_meta_147825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375812375283761151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147825_aux.witness, PEqualNP.Outside.L_meta_147825_aux.basis, by decide, ?_⟩
  decide +kernel
