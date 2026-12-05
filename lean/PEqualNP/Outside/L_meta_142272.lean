import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142272_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142272_aux

theorem PEqualNP.Outside.L_meta_142272 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060807937792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142272_aux.witness, PEqualNP.Outside.L_meta_142272_aux.basis, by decide, ?_⟩
  decide +kernel
