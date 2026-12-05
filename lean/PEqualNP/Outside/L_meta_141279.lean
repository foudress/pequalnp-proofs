import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141279_aux

theorem PEqualNP.Outside.L_meta_141279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269775151887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141279_aux.witness, PEqualNP.Outside.L_meta_141279_aux.basis, by decide, ?_⟩
  decide +kernel
