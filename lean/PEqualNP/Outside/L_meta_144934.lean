import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144934_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144934_aux

theorem PEqualNP.Outside.L_meta_144934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456857136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144934_aux.witness, PEqualNP.Outside.L_meta_144934_aux.basis, by decide, ?_⟩
  decide +kernel
