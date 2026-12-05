import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165960_aux

theorem PEqualNP.Outside.L_meta_165960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544251624925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165960_aux.witness, PEqualNP.Outside.L_meta_165960_aux.basis, by decide, ?_⟩
  decide +kernel
