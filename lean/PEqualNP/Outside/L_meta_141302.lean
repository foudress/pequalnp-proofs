import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141302_aux

theorem PEqualNP.Outside.L_meta_141302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640793943634000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141302_aux.witness, PEqualNP.Outside.L_meta_141302_aux.basis, by decide, ?_⟩
  decide +kernel
