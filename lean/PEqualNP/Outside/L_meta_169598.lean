import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169598_aux

theorem PEqualNP.Outside.L_meta_169598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586812739364585676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169598_aux.witness, PEqualNP.Outside.L_meta_169598_aux.basis, by decide, ?_⟩
  decide +kernel
