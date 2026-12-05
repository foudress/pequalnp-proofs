import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165947_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165947_aux

theorem PEqualNP.Outside.L_meta_165947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216322396515772928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165947_aux.witness, PEqualNP.Outside.L_meta_165947_aux.basis, by decide, ?_⟩
  decide +kernel
