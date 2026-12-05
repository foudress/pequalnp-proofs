import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142677_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142677_aux

theorem PEqualNP.Outside.L_meta_142677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160126734095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142677_aux.witness, PEqualNP.Outside.L_meta_142677_aux.basis, by decide, ?_⟩
  decide +kernel
