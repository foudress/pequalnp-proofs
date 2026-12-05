import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149861_aux

theorem PEqualNP.Outside.L_meta_149861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609731104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149861_aux.witness, PEqualNP.Outside.L_meta_149861_aux.basis, by decide, ?_⟩
  decide +kernel
