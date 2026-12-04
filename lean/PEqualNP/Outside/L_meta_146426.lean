import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146426_aux

theorem PEqualNP.Outside.L_meta_146426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8138004526658486272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146426_aux.witness, PEqualNP.Outside.L_meta_146426_aux.basis, by decide, ?_⟩
  decide +kernel
