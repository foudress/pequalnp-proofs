import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159395_aux

theorem PEqualNP.Outside.L_meta_159395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446558260539381504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159395_aux.witness, PEqualNP.Outside.L_meta_159395_aux.basis, by decide, ?_⟩
  decide +kernel
