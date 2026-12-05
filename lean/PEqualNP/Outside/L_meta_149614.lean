import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149614_aux

theorem PEqualNP.Outside.L_meta_149614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3481335632923471952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149614_aux.witness, PEqualNP.Outside.L_meta_149614_aux.basis, by decide, ?_⟩
  decide +kernel
