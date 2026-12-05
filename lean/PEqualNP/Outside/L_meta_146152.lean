import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146152_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.and, [12, 0]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146152_aux

theorem PEqualNP.Outside.L_meta_146152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259361138519179264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_146152_aux.witness, PEqualNP.Outside.L_meta_146152_aux.basis, by decide, ?_⟩
  decide +kernel
