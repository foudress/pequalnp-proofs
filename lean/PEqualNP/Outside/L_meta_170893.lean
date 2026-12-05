import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170893_aux

theorem PEqualNP.Outside.L_meta_170893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187651412787182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170893_aux.witness, PEqualNP.Outside.L_meta_170893_aux.basis, by decide, ?_⟩
  decide +kernel
