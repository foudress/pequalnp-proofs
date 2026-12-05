import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165194_aux

theorem PEqualNP.Outside.L_meta_165194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379693937925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165194_aux.witness, PEqualNP.Outside.L_meta_165194_aux.basis, by decide, ?_⟩
  decide +kernel
