import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156806_aux

theorem PEqualNP.Outside.L_meta_156806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034289368825856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156806_aux.witness, PEqualNP.Outside.L_meta_156806_aux.basis, by decide, ?_⟩
  decide +kernel
