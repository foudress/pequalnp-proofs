import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144872_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144872_aux

theorem PEqualNP.Outside.L_meta_144872 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060821307340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144872_aux.witness, PEqualNP.Outside.L_meta_144872_aux.basis, by decide, ?_⟩
  decide +kernel
