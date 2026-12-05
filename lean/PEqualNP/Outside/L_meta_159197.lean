import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159197_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159197_aux

theorem PEqualNP.Outside.L_meta_159197 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462525718396927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159197_aux.witness, PEqualNP.Outside.L_meta_159197_aux.basis, by decide, ?_⟩
  decide +kernel
