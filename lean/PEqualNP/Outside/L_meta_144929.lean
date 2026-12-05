import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144929_aux

theorem PEqualNP.Outside.L_meta_144929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636623816032443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144929_aux.witness, PEqualNP.Outside.L_meta_144929_aux.basis, by decide, ?_⟩
  decide +kernel
