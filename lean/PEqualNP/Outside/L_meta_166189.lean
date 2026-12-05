import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166189_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166189_aux

theorem PEqualNP.Outside.L_meta_166189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691237172735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166189_aux.witness, PEqualNP.Outside.L_meta_166189_aux.basis, by decide, ?_⟩
  decide +kernel
