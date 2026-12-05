import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165890_aux

theorem PEqualNP.Outside.L_meta_165890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362432923352154304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165890_aux.witness, PEqualNP.Outside.L_meta_165890_aux.basis, by decide, ?_⟩
  decide +kernel
