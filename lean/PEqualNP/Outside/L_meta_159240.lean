import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159240_aux

theorem PEqualNP.Outside.L_meta_159240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379753029241274367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159240_aux.witness, PEqualNP.Outside.L_meta_159240_aux.basis, by decide, ?_⟩
  decide +kernel
