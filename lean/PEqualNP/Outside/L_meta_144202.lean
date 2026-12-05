import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144202_aux

theorem PEqualNP.Outside.L_meta_144202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17922348190451431608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144202_aux.witness, PEqualNP.Outside.L_meta_144202_aux.basis, by decide, ?_⟩
  decide +kernel
