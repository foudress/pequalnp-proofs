import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [12, 1]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171095_aux

theorem PEqualNP.Outside.L_meta_171095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289300204763217919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171095_aux.witness, PEqualNP.Outside.L_meta_171095_aux.basis, by decide, ?_⟩
  decide +kernel
