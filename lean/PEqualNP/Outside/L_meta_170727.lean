import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170727_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170727_aux

theorem PEqualNP.Outside.L_meta_170727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669010566152320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170727_aux.witness, PEqualNP.Outside.L_meta_170727_aux.basis, by decide, ?_⟩
  decide +kernel
