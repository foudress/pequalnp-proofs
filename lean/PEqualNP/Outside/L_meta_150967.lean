import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150967_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150967_aux

theorem PEqualNP.Outside.L_meta_150967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463332920197290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150967_aux.witness, PEqualNP.Outside.L_meta_150967_aux.basis, by decide, ?_⟩
  decide +kernel
