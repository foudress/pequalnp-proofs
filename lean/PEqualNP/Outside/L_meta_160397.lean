import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160397_aux

theorem PEqualNP.Outside.L_meta_160397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336634395918240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160397_aux.witness, PEqualNP.Outside.L_meta_160397_aux.basis, by decide, ?_⟩
  decide +kernel
