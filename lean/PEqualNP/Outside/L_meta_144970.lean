import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144970_aux

theorem PEqualNP.Outside.L_meta_144970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709518976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144970_aux.witness, PEqualNP.Outside.L_meta_144970_aux.basis, by decide, ?_⟩
  decide +kernel
