import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146118_aux

theorem PEqualNP.Outside.L_meta_146118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567460359372800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_146118_aux.witness, PEqualNP.Outside.L_meta_146118_aux.basis, by decide, ?_⟩
  decide +kernel
