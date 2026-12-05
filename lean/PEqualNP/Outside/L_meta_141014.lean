import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [3, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141014_aux

theorem PEqualNP.Outside.L_meta_141014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400842693120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_141014_aux.witness, PEqualNP.Outside.L_meta_141014_aux.basis, by decide, ?_⟩
  decide +kernel
