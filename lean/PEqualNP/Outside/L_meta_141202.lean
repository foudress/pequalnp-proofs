import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141202_aux

theorem PEqualNP.Outside.L_meta_141202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479156084412175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141202_aux.witness, PEqualNP.Outside.L_meta_141202_aux.basis, by decide, ?_⟩
  decide +kernel
