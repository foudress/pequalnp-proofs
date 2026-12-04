import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147252_aux

theorem PEqualNP.Outside.L_meta_147252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607842546044187440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147252_aux.witness, PEqualNP.Outside.L_meta_147252_aux.basis, by decide, ?_⟩
  decide +kernel
