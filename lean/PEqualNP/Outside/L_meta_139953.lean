import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [9, 13]⟩], 14⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139953_aux

theorem PEqualNP.Outside.L_meta_139953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17917849259575607296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_139953_aux.witness, PEqualNP.Outside.L_meta_139953_aux.basis, by decide, ?_⟩
  decide +kernel
