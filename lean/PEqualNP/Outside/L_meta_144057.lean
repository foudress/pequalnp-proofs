import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144057_aux

theorem PEqualNP.Outside.L_meta_144057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573991489470463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144057_aux.witness, PEqualNP.Outside.L_meta_144057_aux.basis, by decide, ?_⟩
  decide +kernel
