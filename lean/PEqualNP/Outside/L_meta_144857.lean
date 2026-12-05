import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144857_aux

theorem PEqualNP.Outside.L_meta_144857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170081276887040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144857_aux.witness, PEqualNP.Outside.L_meta_144857_aux.basis, by decide, ?_⟩
  decide +kernel
