import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166909_aux

theorem PEqualNP.Outside.L_meta_166909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4291664467148607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166909_aux.witness, PEqualNP.Outside.L_meta_166909_aux.basis, by decide, ?_⟩
  decide +kernel
