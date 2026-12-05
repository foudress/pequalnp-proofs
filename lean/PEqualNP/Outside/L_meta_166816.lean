import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166816_aux

theorem PEqualNP.Outside.L_meta_166816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395964110451488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166816_aux.witness, PEqualNP.Outside.L_meta_166816_aux.basis, by decide, ?_⟩
  decide +kernel
