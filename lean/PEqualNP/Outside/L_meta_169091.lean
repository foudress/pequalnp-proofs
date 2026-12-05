import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169091_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169091_aux

theorem PEqualNP.Outside.L_meta_169091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192543981208928240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169091_aux.witness, PEqualNP.Outside.L_meta_169091_aux.basis, by decide, ?_⟩
  decide +kernel
