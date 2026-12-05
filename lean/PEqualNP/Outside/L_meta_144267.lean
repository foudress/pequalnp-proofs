import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144267_aux

theorem PEqualNP.Outside.L_meta_144267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445320141642854640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144267_aux.witness, PEqualNP.Outside.L_meta_144267_aux.basis, by decide, ?_⟩
  decide +kernel
