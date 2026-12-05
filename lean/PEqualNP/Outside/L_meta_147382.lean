import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147382_aux

theorem PEqualNP.Outside.L_meta_147382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722087436479488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147382_aux.witness, PEqualNP.Outside.L_meta_147382_aux.basis, by decide, ?_⟩
  decide +kernel
