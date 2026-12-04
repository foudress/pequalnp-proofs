import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147293_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147293_aux

theorem PEqualNP.Outside.L_meta_147293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335600192000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147293_aux.witness, PEqualNP.Outside.L_meta_147293_aux.basis, by decide, ?_⟩
  decide +kernel
